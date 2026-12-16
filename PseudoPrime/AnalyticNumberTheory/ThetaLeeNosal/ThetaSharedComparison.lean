/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaSharedEdge
import PseudoPrime.Analysis.LogTaylorBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # A common quadratic comparison for the shared theta intervals -/

public section

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- Bound log L by the tangent at 35/2 using a rational enclosure
of the intercept. This controls the right side of the comparison. -/
private theorem tangent_log {L : ℝ} (hl : 35 / 2 ≤ L) :
    Real.log L ≤ 2863 / 1000 + 2 * (L - 35 / 2) / 35 := by
  have hb :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck (35 / 2) 4 16 2 (2863 / 1000) = true from by
          decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hb
  have hp : 0 < L := by linarith only [hl]
  have ht := Real.log_le_sub_one_of_pos (div_pos hp (by norm_num only : (0 : ℝ) < 35 / 2))
  rw [Real.log_div hp.ne' (by norm_num only)] at ht
  linarith only [ht, hb]

/-- The chord of log on the two endpoint arguments supplies a lower
estimate for the logarithm in the tail term throughout the middle band. -/
private theorem chord_log {L : ℝ} (hl : 35 / 2 ≤ L) (hu : L ≤ 22) :
    261 / 100 + 57 / 1000 * (L - 35 / 2) ≤ Real.log (Real.pi * (2 * L / 7 - 2 / 3)) := by
  have h0 : 261 / 100 ≤ Real.log (Real.pi * (13 / 3)) := by
    have h :=
      (Analysis.rationalLogIntervalCheck_sound
          (show Analysis.rationalLogIntervalCheck (6283 / 2000 * (13 / 3)) 4 16 (261 / 100) 4 = true
            from by decide +kernel)).1
    norm_num only [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat] at h
    exact h.trans (Real.log_le_log (by norm_num only) (by linarith only [Real.pi_gt_d4]))
  have h1 : 5733 / 2000 ≤ Real.log (Real.pi * (118 / 21)) := by
    have h :=
      (Analysis.rationalLogIntervalCheck_sound
          (show
            Analysis.rationalLogIntervalCheck (6283 / 2000 * (118 / 21)) 4 16 (28665 / 10000) 4 =
              true
            from by decide +kernel)).1
    norm_num only [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat] at h
    exact h.trans (Real.log_le_log (by norm_num only) (by linarith only [Real.pi_gt_d4]))
  let a := (22 - L) * 2 / 9
  let b := (L - 35 / 2) * 2 / 9
  have ha : 0 ≤ a := by
    unfold a; linarith only [hu]
  have hb : 0 ≤ b := by
    unfold b; linarith only [hl]
  have h :=
    strictConcaveOn_log_Ioi.concaveOn.2
      (show Real.pi * (13 / 3) ∈ Set.Ioi (0 : ℝ) from mul_pos Real.pi_pos (by norm_num only))
      (show Real.pi * (118 / 21) ∈ Set.Ioi (0 : ℝ) from mul_pos Real.pi_pos (by norm_num only)) ha
      hb
      (by
        unfold a b; ring)
  simp only [smul_eq_mul] at h
  rw [show a * (Real.pi * (13 / 3)) + b * (Real.pi * (118 / 21)) = Real.pi * (2 * L / 7 - 2 / 3) by
      unfold a b; ring] at h
  refine
    le_trans ?_
      ((add_le_add (mul_le_mul_of_nonneg_left h0 ha) (mul_le_mul_of_nonneg_left h1 hb)).trans h)
  unfold a b
  exact le_of_eq (by ring)

/-- For the middle band the logarithm leaves a nonnegative tail argument.
The chord bounds it above by the linear argument used in the quadratic. -/
private theorem tail_argument {L : ℝ} (hl : 35 / 2 ≤ L) (hu : L ≤ 22) :
    let A := L / 2 - Real.log (Real.pi * (2 * L / 7 - 2 / 3))
    0 ≤ A ∧ A ≤ 614 / 100 + 443 / 1000 * (L - 35 / 2) := by
  have hq : 0 < 2 * L / 7 - 2 / 3 := by linarith only [hl]
  have hp := mul_le_mul_of_nonneg_right Real.pi_lt_d4.le hq.le
  have ht :=
    Real.log_le_log (mul_pos Real.pi_pos hq)
      (show Real.pi * (2 * L / 7 - 2 / 3) ≤ 32 by linarith only [hp, hu])
  rw [show (32 : ℝ) = 2 ^ 5 by norm_num only, Real.log_pow] at ht
  norm_num only [Nat.cast_ofNat] at ht
  exact ⟨by linarith only [hl, ht, Real.log_two_lt_d9], by linarith only [chord_log hl hu]⟩

/-- A single positive quadratic covers all strips. Clear the common
denominator and use the tangent, chord and upper approximation to pi. -/
theorem shared_quadratic {L : ℝ} (hl : 35 / 2 ≤ L) (hu : L ≤ 22) :
    let q := 2 * L / 7 - 2 / 3
    let A := L / 2 - Real.log (Real.pi * q)
    q / 2 + phaseCap L + (A ^ 2 + 3 / 2 * A + 3 / 2) / (2 * Real.pi) - 404 / 5000 ≤
      L * (L - Real.log L) / (8 * Real.pi) := by
  intro q A
  let t := L - 35 / 2
  let B := 614 / 100 + 443 / 1000 * t
  have ha : 0 ≤ A ∧ A ≤ B := tail_argument hl hu
  have hs := pow_le_pow_left₀ ha.1 ha.2 2
  have hc : 0 ≤ q / 2 + phaseCap L - 404 / 5000 := by
    unfold q phaseCap
    linarith only [hl]
  have hp := mul_le_mul_of_nonneg_right Real.pi_lt_d4.le hc
  have ht := mul_le_mul_of_nonneg_left (tangent_log hl) (by linarith only [hl] : 0 ≤ L)
  have he :
    (A ^ 2 + 3 / 2 * A + 3 / 2) / (2 * Real.pi) * (8 * Real.pi) =
      4 * (A ^ 2 + 3 / 2 * A + 3 / 2) := by
    rw [show 8 * Real.pi = 2 * Real.pi * 4 by ring, ← mul_assoc,
      div_mul_cancel₀ _ (mul_pos (by norm_num only) Real.pi_pos).ne', mul_comm]
  apply (le_div_iff₀ (mul_pos (by norm_num only) Real.pi_pos)).2
  unfold B t at hs
  have hab := ha.2
  unfold B t at hab
  unfold q phaseCap at hp ⊢
  linarith only [he, hp, ht, hs, hab, sq_nonneg (L - 18), sq_nonneg (L - 35 / 2), hl]

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
