/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevScale43
import PseudoPrime.Analysis.NumericalLogBounds
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroCountErrorNumerics

/-! # Chebyshev error after bounding the scaled zero terms -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For `L ≥ 43`, the selected dimensionless width lies in `(0, 1/2]`,
the averaging width is at least one, and the width, cutoff and logarithms
have the forms used in the normalized Chebyshev estimate. -/
theorem scale43_identities {L : ℝ} (hL : 43 ≤ L) :
    let δ := L / (Real.pi * Real.exp (L / 2))
    let h := Real.exp (L / 2) * L / Real.pi
    0 < δ ∧
      δ ≤ 1 / 2 ∧
      1 ≤ h ∧
      h = Real.exp L * δ ∧
      2 / δ = 2 * Real.pi * Real.exp (L / 2) / L ∧
      Real.log ((2 / δ) / (2 * Real.pi)) = L / 2 - Real.log L ∧
      Real.log (2 / δ) = L / 2 - Real.log L + Real.log (2 * Real.pi) := by
  dsimp only
  have hl : 0 < L := by linarith only [hL]
  have hp : 0 < Real.pi := Real.pi_pos
  have he : 0 < Real.exp (L / 2) := Real.exp_pos _
  have hδ : 0 < L / (Real.pi * Real.exp (L / 2)) := div_pos hl (mul_pos hp he)
  have hu : L / (Real.pi * Real.exp (L / 2)) ≤ 1 / 2 := by
    apply (div_le_iff₀ (mul_pos hp he)).2
    have hh := exp_half_lower hL
    nlinarith only [hL, hh, hp, Real.pi_gt_three]
  have he1 : (1 : ℝ) ≤ Real.exp (L / 2) := by
    have hh := exp_half_lower hL
    linarith only [hh, hL]
  have hw : 1 ≤ Real.exp (L / 2) * L / Real.pi := by
    apply (le_div_iff₀ hp).2
    have hm := mul_le_mul_of_nonneg_left hL he.le
    nlinarith only [hm, he1, Real.pi_lt_four]
  have hs : Real.exp L = Real.exp (L / 2) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hwid : Real.exp (L / 2) * L / Real.pi = Real.exp L * (L / (Real.pi * Real.exp (L / 2))) := by
    rw [hs]
    rw [sq, mul_assoc, div_mul_eq_div_div, mul_div_cancel₀ _ he.ne', mul_div_assoc]
  have hT : 2 / (L / (Real.pi * Real.exp (L / 2))) = 2 * Real.pi * Real.exp (L / 2) / L := by
    rw [div_div_eq_mul_div, mul_assoc]
  have hTpi : (2 / (L / (Real.pi * Real.exp (L / 2)))) / (2 * Real.pi) = Real.exp (L / 2) / L := by
    rw [hT]
    rw [div_right_comm, mul_div_cancel_left₀ _ (mul_pos zero_lt_two hp).ne']
  have hlog1 :
    Real.log ((2 / (L / (Real.pi * Real.exp (L / 2)))) / (2 * Real.pi)) = L / 2 - Real.log L := by
    rw [hTpi, Real.log_div he.ne' hl.ne', Real.log_exp]
  have hlog2 :
    Real.log (2 / (L / (Real.pi * Real.exp (L / 2)))) =
      L / 2 - Real.log L + Real.log (2 * Real.pi) := by
    rw [hT]
    have heq : 2 * Real.pi * Real.exp (L / 2) / L = (2 * Real.pi) * (Real.exp (L / 2) / L) := by
      ring
    rw [heq, Real.log_mul (ne_of_gt (mul_pos (by norm_num only) hp)) (ne_of_gt (div_pos he hl)),
      Real.log_div he.ne' hl.ne', Real.log_exp]
    ring
  exact ⟨hδ, hu, hw, hwid, hT, hlog1, hlog2⟩

/-- Replacing the raw square-root and three-halves powers by their linear
scale bounds preserves the explicit Chebyshev error estimate. -/
private theorem psi_error_scaled_raw {x h T δ : ℝ} (hx0 : 0 < x) (hh : 0 < h) (hT : 1000 ≤ T)
    (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) (hwidth : h = x * δ)
    (hb :
      |Chebyshev.psi x - x| ≤
        h / 2 + Real.log (2 * Real.pi) +
          Real.sqrt (x + h) * ((Real.log (T / (2 * Real.pi))) ^ 2 / (2 * Real.pi) + 1) +
          ((x + h) ^ (3 / 2 : ℝ) + x ^ (3 / 2 : ℝ)) / h * (Real.log T / (Real.pi * T)) +
          1 / h) :
    |Chebyshev.psi x - x| ≤
      h / 2 + Real.log (2 * Real.pi) +
        (Real.sqrt x * (1 + δ / 2)) * ((Real.log (T / (2 * Real.pi))) ^ 2 / (2 * Real.pi) + 1) +
        (x ^ (3 / 2 : ℝ) * (1 + 2 * δ) + x ^ (3 / 2 : ℝ)) / h * (Real.log T / (Real.pi * T)) +
        1 / h := by
  have hp := scale_power_bounds hx0 hδ hδ2
  rw [← hwidth] at hp
  have ht0 : 0 ≤ T := by linarith only [hT]
  have hlog : 0 ≤ Real.log T := Real.log_nonneg (by linarith only [hT])
  have hc : 0 ≤ (Real.log (T / (2 * Real.pi))) ^ 2 / (2 * Real.pi) + 1 := by
    have h :=
      div_nonneg (sq_nonneg (Real.log (T / (2 * Real.pi))))
        (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num only) Real.pi_pos.le)
    linarith only [h]
  have hf : 0 ≤ Real.log T / (Real.pi * T) := div_nonneg hlog (mul_nonneg Real.pi_pos.le ht0)
  have hl := mul_le_mul_of_nonneg_right hp.1 hc
  have hhpow :
    (x + h) ^ (3 / 2 : ℝ) + x ^ (3 / 2 : ℝ) ≤ x ^ (3 / 2 : ℝ) * (1 + 2 * δ) + x ^ (3 / 2 : ℝ) :=
    add_le_add hp.2 le_rfl
  have hhdiv := div_le_div_of_nonneg_right hhpow hh.le
  have hhigh := mul_le_mul_of_nonneg_right hhdiv hf
  linarith only [hb, hl, hhigh]

/-- Under RH, a `log t` zero-count error up to `T` and the stated ordinate
tail bound give the scaled Chebyshev error estimate. The count and tail
hypotheses are separate, allowing a finite zero-count range. -/
theorem psi_error_scaled_tail (hRH : RiemannHypothesis) {x h T δ : ℝ} (hx0 : 0 < x) (hh : 0 < h)
    (hx : 1 < x - h) (hT : 1000 ≤ T) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) (hwidth : h = x * δ)
    (hQ :
      ∀ t ∈ Set.Icc (2 * Real.pi * Real.exp 1) T,
        |positiveZeroCount t -
              (t / (2 * Real.pi) * Real.log (t / (2 * Real.pi)) - t / (2 * Real.pi) + 7 / 8)| ≤
          Real.log t)
    (hTail : ordinateTail T ≤ Real.log T / (Real.pi * T)) :
    |Chebyshev.psi x - x| ≤
      h / 2 + Real.log (2 * Real.pi) +
        (Real.sqrt x * (1 + δ / 2)) * ((Real.log (T / (2 * Real.pi))) ^ 2 / (2 * Real.pi) + 1) +
        (x ^ (3 / 2 : ℝ) * (1 + 2 * δ) + x ^ (3 / 2 : ℝ)) / h * (Real.log T / (Real.pi * T)) +
        1 / h := by
  have hbase : 2 * Real.pi * Real.exp 1 ≤ T := by
    have hp :=
      mul_le_mul Real.pi_lt_four.le Real.exp_one_lt_three.le (Real.exp_pos 1).le
        (by norm_num only : (0 : ℝ) ≤ 4)
    nlinarith only [hp, hT]
  exact
    psi_error_scaled_raw hx0 hh hT hδ hδ2 hwidth (psi_error_of_coarse_tail hRH hbase hh hx hQ hTail)

/-- Under RH and a positive-height zero-count error bounded by `log t`,
bound the Chebyshev error with the displayed linear estimates. The width is
`xδ`, with `0 ≤ δ ≤ 1/2`, and the cutoff is at least 1000. -/
theorem psi_error_scaled_coarse (hRH : RiemannHypothesis) {x h T δ : ℝ} (hx0 : 0 < x) (hh : 0 < h)
    (hx : 1 < x - h) (hT : 1000 ≤ T) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) (hwidth : h = x * δ)
    (hQ :
      ∀ t ∈ Set.Ici (2 * Real.pi * Real.exp 1),
        |positiveZeroCount t -
              (t / (2 * Real.pi) * Real.log (t / (2 * Real.pi)) - t / (2 * Real.pi) + 7 / 8)| ≤
          Real.log t) :
    |Chebyshev.psi x - x| ≤
      h / 2 + Real.log (2 * Real.pi) +
        (Real.sqrt x * (1 + δ / 2)) * ((Real.log (T / (2 * Real.pi))) ^ 2 / (2 * Real.pi) + 1) +
        (x ^ (3 / 2 : ℝ) * (1 + 2 * δ) + x ^ (3 / 2 : ℝ)) / h * (Real.log T / (Real.pi * T)) +
        1 / h := by
  exact psi_error_scaled_raw hx0 hh hT hδ hδ2 hwidth (psi_error_of_coarse hRH hT hh hx hQ)

/-- Under RH and the stated Rosser-type zero-count hypothesis, bound the
Chebyshev error using linear estimates for the low- and high-zero factors.
The width is `xδ`, with `0 ≤ δ ≤ 1/2`, and the cutoff is at least 1000. -/
theorem psi_error_scaled (hRH : RiemannHypothesis) {x h T δ : ℝ} (hx0 : 0 < x) (hh : 0 < h)
    (hx : 1 < x - h) (hT : 1000 ≤ T) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) (hwidth : h = x * δ)
    (hQ :
      ∀ t ∈ Set.Ici (2 * Real.pi * Real.exp 1),
        |positiveZeroCount t -
              (t / (2 * Real.pi) * Real.log (t / (2 * Real.pi)) - t / (2 * Real.pi) + 7 / 8)| ≤
          (137 / 1000 : ℝ) * Real.log t + (443 / 1000 : ℝ) * Real.log (Real.log t) + 397 / 250 +
            1 / (5 * t)) :
    |Chebyshev.psi x - x| ≤
      h / 2 + Real.log (2 * Real.pi) +
        (Real.sqrt x * (1 + δ / 2)) * ((Real.log (T / (2 * Real.pi))) ^ 2 / (2 * Real.pi) + 1) +
        (x ^ (3 / 2 : ℝ) * (1 + 2 * δ) + x ^ (3 / 2 : ℝ)) / h * (Real.log T / (Real.pi * T)) +
        1 / h := by
  apply psi_error_scaled_coarse hRH hx0 hh hx hT hδ hδ2 hwidth
  intro t ht
  exact (hQ t ht).trans (rosser_error_le_log ht)

/-- Normalize a Chebyshev estimate with any zero-sum factor B by the square root
of x. The positive relative width fixes the cutoff at two over that width, so the
tail factor cancels identically for both coarse and refined zero sums. -/
theorem normalize_psi_error {x h δ : ℝ} (hx : 0 < x) (hd : 0 < δ) (hw : h = x * δ) (B : ℝ)
    (hb :
      |Chebyshev.psi x - x| ≤
        h / 2 + Real.log (2 * Real.pi) + (Real.sqrt x * (1 + δ / 2)) * B +
          (x ^ (3 / 2 : ℝ) * (1 + 2 * δ) + x ^ (3 / 2 : ℝ)) / h *
            (Real.log (2 / δ) / (Real.pi * (2 / δ))) +
          1 / h) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      h / (2 * Real.sqrt x) + Real.log (2 * Real.pi) / Real.sqrt x + (1 + δ / 2) * B +
        (1 + δ) * Real.log (2 / δ) / Real.pi +
        1 / (h * Real.sqrt x) := by
  have hs := Real.sqrt_pos.2 hx
  have hp : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num only, Real.rpow_add hx, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have htail :
    (x ^ (3 / 2 : ℝ) * (1 + 2 * δ) + x ^ (3 / 2 : ℝ)) / h *
        (Real.log (2 / δ) / (Real.pi * (2 / δ))) =
      Real.sqrt x * ((1 + δ) * Real.log (2 / δ) / Real.pi) := by
    rw [hw, hp, div_mul_div_comm, mul_mul_mul_comm x δ, mul_div_cancel₀ _ hd.ne']
    apply (div_eq_iff (mul_ne_zero (mul_pos hx Real.pi_pos).ne' two_ne_zero)).2
    rw [mul_right_comm _ Real.pi, ← mul_assoc, mul_right_comm _ _ Real.pi,
      mul_assoc (Real.sqrt x) _ Real.pi, div_mul_cancel₀ _ Real.pi_ne_zero]
    ring
  refine (div_le_div_of_nonneg_right hb hs.le).trans_eq ?_
  rw [htail, add_div, add_div, add_div, add_div, mul_assoc (Real.sqrt x),
    mul_div_cancel_left₀ _ hs.ne', mul_div_cancel_left₀ _ hs.ne', div_div, div_div]

/-- Normalize a scaled Chebyshev error bound at cutoff `2 / δ`. The width
is `xδ`, and the positivity assumptions justify all divisions. -/
private theorem psi_error_normalized_raw {x h δ : ℝ} (hx0 : 0 < x) (hδ : 0 < δ) (hwidth : h = x * δ)
    (hb :
      |Chebyshev.psi x - x| ≤
        h / 2 + Real.log (2 * Real.pi) +
          (Real.sqrt x * (1 + δ / 2)) *
            ((Real.log ((2 / δ) / (2 * Real.pi))) ^ 2 / (2 * Real.pi) + 1) +
          (x ^ (3 / 2 : ℝ) * (1 + 2 * δ) + x ^ (3 / 2 : ℝ)) / h *
            (Real.log (2 / δ) / (Real.pi * (2 / δ))) +
          1 / h) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      h / (2 * Real.sqrt x) + Real.log (2 * Real.pi) / Real.sqrt x +
        (1 + δ / 2) * ((Real.log ((2 / δ) / (2 * Real.pi))) ^ 2 / (2 * Real.pi) + 1) +
        (1 + δ) * Real.log (2 / δ) / Real.pi +
        1 / (h * Real.sqrt x) := by
  exact normalize_psi_error hx0 hδ hwidth _ hb

/-- Under RH, the stated zero-count estimate only through the selected
cutoff and an inverse-square ordinate-tail bound imply the normalized
Chebyshev error estimate. Both analytic inputs remain explicit. -/
theorem psi_error_normalized_tail (hRH : RiemannHypothesis) {x h δ : ℝ} (hx0 : 0 < x) (hh : 0 < h)
    (hx : 1 < x - h) (hT : 1000 ≤ 2 / δ) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hwidth : h = x * δ)
    (hQ :
      ∀ t ∈ Set.Icc (2 * Real.pi * Real.exp 1) (2 / δ),
        |positiveZeroCount t -
              (t / (2 * Real.pi) * Real.log (t / (2 * Real.pi)) - t / (2 * Real.pi) + 7 / 8)| ≤
          Real.log t)
    (hTail : ordinateTail (2 / δ) ≤ Real.log (2 / δ) / (Real.pi * (2 / δ))) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      h / (2 * Real.sqrt x) + Real.log (2 * Real.pi) / Real.sqrt x +
        (1 + δ / 2) * ((Real.log ((2 / δ) / (2 * Real.pi))) ^ 2 / (2 * Real.pi) + 1) +
        (1 + δ) * Real.log (2 / δ) / Real.pi +
        1 / (h * Real.sqrt x) := by
  exact
    psi_error_normalized_raw hx0 hδ hwidth
      (psi_error_scaled_tail hRH hx0 hh hx hT hδ.le hδ2 hwidth hQ hTail)

/-- Under RH and a positive-height zero-count error bounded by `log t`,
normalize the Chebyshev error by `sqrt x` for width `xδ` and cutoff `2/δ`.
The coarse zero-count estimate remains an explicit hypothesis. -/
theorem psi_error_normalized_coarse (hRH : RiemannHypothesis) {x h δ : ℝ} (hx0 : 0 < x) (hh : 0 < h)
    (hx : 1 < x - h) (hT : 1000 ≤ 2 / δ) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hwidth : h = x * δ)
    (hQ :
      ∀ t ∈ Set.Ici (2 * Real.pi * Real.exp 1),
        |positiveZeroCount t -
              (t / (2 * Real.pi) * Real.log (t / (2 * Real.pi)) - t / (2 * Real.pi) + 7 / 8)| ≤
          Real.log t) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      h / (2 * Real.sqrt x) + Real.log (2 * Real.pi) / Real.sqrt x +
        (1 + δ / 2) * ((Real.log ((2 / δ) / (2 * Real.pi))) ^ 2 / (2 * Real.pi) + 1) +
        (1 + δ) * Real.log (2 / δ) / Real.pi +
        1 / (h * Real.sqrt x) := by
  exact
    psi_error_normalized_raw hx0 hδ hwidth
      (psi_error_scaled_coarse hRH hx0 hh hx hT hδ.le hδ2 hwidth hQ)

/-- Under RH and the stated zero-count hypothesis, normalize the Chebyshev
error by `sqrt x` when the width is `xδ` and the cutoff is `2/δ`. The
inverse-width factor is retained until the cutoff is substituted. -/
theorem psi_error_normalized (hRH : RiemannHypothesis) {x h δ : ℝ} (hx0 : 0 < x) (hh : 0 < h)
    (hx : 1 < x - h) (hT : 1000 ≤ 2 / δ) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hwidth : h = x * δ)
    (hQ :
      ∀ t ∈ Set.Ici (2 * Real.pi * Real.exp 1),
        |positiveZeroCount t -
              (t / (2 * Real.pi) * Real.log (t / (2 * Real.pi)) - t / (2 * Real.pi) + 7 / 8)| ≤
          (137 / 1000 : ℝ) * Real.log t + (443 / 1000 : ℝ) * Real.log (Real.log t) + 397 / 250 +
            1 / (5 * t)) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      h / (2 * Real.sqrt x) + Real.log (2 * Real.pi) / Real.sqrt x +
        (1 + δ / 2) * ((Real.log ((2 / δ) / (2 * Real.pi))) ^ 2 / (2 * Real.pi) + 1) +
        (1 + δ) * Real.log (2 / δ) / Real.pi +
        1 / (h * Real.sqrt x) := by
  apply psi_error_normalized_coarse hRH hx0 hh hx hT hδ hδ2 hwidth
  intro t ht
  exact (hQ t ht).trans (rosser_error_le_log ht)

/-- Under RH and the stated Rosser-type zero-count bound, the normalized
Chebyshev error satisfies the explicit logarithmic-scale estimate for
`L ≥ 43`. The last term absorbs the constant and inverse-width terms. -/
theorem psi_error_log_scale (hRH : RiemannHypothesis) {L : ℝ} (hL : 43 ≤ L)
    (hQ :
      ∀ t ∈ Set.Ici (2 * Real.pi * Real.exp 1),
        |positiveZeroCount t -
              (t / (2 * Real.pi) * Real.log (t / (2 * Real.pi)) - t / (2 * Real.pi) + 7 / 8)| ≤
          (137 / 1000 : ℝ) * Real.log t + (443 / 1000 : ℝ) * Real.log (Real.log t) + 397 / 250 +
            1 / (5 * t)) :
    let δ := L / (Real.pi * Real.exp (L / 2))
    |Chebyshev.psi (Real.exp L) - Real.exp L| / Real.exp (L / 2) ≤
      L / (2 * Real.pi) + (1 + δ / 2) * ((L / 2 - Real.log L) ^ 2 / (2 * Real.pi) + 1) +
        (1 + δ) * (L / 2 - Real.log L + Real.log (2 * Real.pi)) / Real.pi +
        3 / Real.exp (L / 2) := by
  dsimp only
  let δ := L / (Real.pi * Real.exp (L / 2))
  let h := Real.exp (L / 2) * L / Real.pi
  have hi := scale43_identities hL
  change
    0 < δ ∧
      δ ≤ 1 / 2 ∧
      1 ≤ h ∧
      h = Real.exp L * δ ∧
      2 / δ = 2 * Real.pi * Real.exp (L / 2) / L ∧
      Real.log ((2 / δ) / (2 * Real.pi)) = L / 2 - Real.log L ∧
      Real.log (2 / δ) = L / 2 - Real.log L + Real.log (2 * Real.pi) at hi
  obtain ⟨hd, hd2, hw1, hwid, hT, hlog1, hlog2⟩ := hi
  have hc := scale43_conditions hL
  change 0 < h ∧ 1 < Real.exp L - h ∧ 1000 ≤ 2 * Real.pi * Real.exp (L / 2) / L at hc
  have ht : 1000 ≤ 2 / δ := by
    rw [hT]; exact hc.2.2
  have hb := psi_error_normalized hRH (Real.exp_pos L) hc.1 hc.2.1 ht hd hd2 hwid hQ
  rw [hlog1, hlog2] at hb
  have he : 0 < Real.exp (L / 2) := Real.exp_pos _
  have hs : Real.sqrt (Real.exp L) = Real.exp (L / 2) := by
    have heq : Real.exp L = Real.exp (L / 2) ^ 2 := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [heq, Real.sqrt_sq_eq_abs, abs_of_pos he]
  rw [hs] at hb
  have hh : h / (2 * Real.exp (L / 2)) = L / (2 * Real.pi) := by
    dsimp only [h]
    rw [div_right_comm, mul_comm (Real.exp (L / 2)), mul_div_mul_right _ _ he.ne', div_div]
  rw [hh] at hb
  have hconst : Real.log (2 * Real.pi) + 1 / h ≤ 3 := by
    have hinv : 1 / h ≤ 1 := (div_le_one₀ (lt_of_lt_of_le (by norm_num only) hw1)).2 hw1
    have hp := Analysis.log_two_mul_pi_lt
    norm_num only at hp
    linarith only [hinv, hp]
  have hconst' := div_le_div_of_nonneg_right hconst he.le
  have heq :
    (Real.log (2 * Real.pi) + 1 / h) / Real.exp (L / 2) =
      Real.log (2 * Real.pi) / Real.exp (L / 2) + 1 / (h * Real.exp (L / 2)) := by
    rw [add_div, div_div]
  rw [heq] at hconst'
  exact le_trans hb (by linarith only [hconst'])

/-- Under RH and the stated Rosser-type zero-count hypothesis, split the
normalized logarithmic-scale Chebyshev bound into its main expression and
the explicit exponentially small remainder. -/
theorem psi_error_main_remainder (hRH : RiemannHypothesis) {L : ℝ} (hL : 43 ≤ L)
    (hQ :
      ∀ t ∈ Set.Ici (2 * Real.pi * Real.exp 1),
        |positiveZeroCount t -
              (t / (2 * Real.pi) * Real.log (t / (2 * Real.pi)) - t / (2 * Real.pi) + 7 / 8)| ≤
          (137 / 1000 : ℝ) * Real.log t + (443 / 1000 : ℝ) * Real.log (Real.log t) + 397 / 250 +
            1 / (5 * t)) :
    let a := L / 2 - Real.log L
    let c := Real.log (2 * Real.pi)
    let δ := L / (Real.pi * Real.exp (L / 2))
    |Chebyshev.psi (Real.exp L) - Real.exp L| / Real.exp (L / 2) ≤
      (a ^ 2 + 2 * a + 2 * c + L) / (2 * Real.pi) + 1 +
        (δ * a ^ 2 / (4 * Real.pi) + δ / 2 + δ * (a + c) / Real.pi + 3 / Real.exp (L / 2)) := by
  dsimp only
  have h := psi_error_log_scale hRH hL hQ
  dsimp only at h
  convert h using 1
  ring

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
