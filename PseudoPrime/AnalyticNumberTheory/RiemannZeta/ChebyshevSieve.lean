/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevSides
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSiftedPsi
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevFiveTerm
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The interval sieve and both one-sided Chebyshev rates -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- At a logarithmic lower bound L at least 43, this is the additive
loss per square root of the upper endpoint in the interval sieve.
The two summands come from the remainder of the sieve and the
excluded prime bases. It decreases along the whole ray. -/
noncomputable def psiSieveLoss (L : ℝ) : ℝ :=
  231.04 / L + L * Real.exp (-(L / 4))

/-- At logarithmic endpoints at least 43 both pieces of the sieve
loss are positive. This permits using the loss to displace peaks. -/
theorem psiSieveLoss_pos {L : ℝ} (hl : 43 ≤ L) : 0 < psiSieveLoss L := by
  have hp : 0 < L := by linarith only [hl]
  exact add_pos (div_pos (by norm_num only) hp) (mul_pos hp (Real.exp_pos _))

/-- For L at least 43 and t at least L, the sieve loss at t is at
most that at L. Use the exponential tangent at zero to control the
linear factor of the decreasing exponential term. -/
theorem psiSieveLoss_anti {L t : ℝ} (hl : 43 ≤ L) (ht : L ≤ t) :
    psiSieveLoss t ≤ psiSieveLoss L := by
  have hp : 0 < L := by linarith only [hl]
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t / 4 - L / 4)) hp.le
  have hh : t ≤ L * Real.exp (t / 4 - L / 4) := by
    linarith only [he,
      mul_nonneg (sub_nonneg.mpr (show 4 ≤ L by linarith only [hl])) (sub_nonneg.mpr ht)]
  have hw := mul_le_mul_of_nonneg_right hh (Real.exp_pos (-(t / 4))).le
  rw [mul_assoc, ← Real.exp_add, show t / 4 - L / 4 + -(t / 4) = -(L / 4) by ring] at hw
  exact add_le_add (div_le_div_of_nonneg_left (by norm_num only) hp ht) hw

/-- If l is the logarithm of t squared for positive t, the two
sieve exponentials are t and t times exp of minus l over four.
The formulas follow by splitting the exponent in half twice. -/
private theorem psi_sieve_exp {t l : ℝ} (ht : 0 < t) (hl : l = Real.log (t ^ 2)) :
    Real.exp (l / 2) = t ∧ Real.exp (l / 4) = t * Real.exp (-(l / 4)) := by
  have hf : Real.exp (l / 2) = t := by
    rw [hl, Real.log_pow, Nat.cast_ofNat, show 2 * Real.log t / 2 = Real.log t by ring,
      Real.exp_log ht]
  refine ⟨hf, ?_⟩
  rw [← hf, ← Real.exp_add, show l / 2 + -(l / 4) = l / 4 by ring]

/-- The main term of the interval sieve is at most four times
the interval length after multiplication by the endpoint logarithm.
Use only the positive correction in its denominator. -/
private theorem psi_sieve_main {l y : ℝ} (hl : 0 < l) (hy : 0 ≤ y) :
    y / ((1 / 4 + 0.5 / l) * l) * l ≤ 4 * y := by
  have ht := div_pos (by norm_num only : (0 : ℝ) < 0.5) hl
  rw [div_mul_eq_mul_div,
    div_le_iff₀ (mul_pos (add_pos (by norm_num only : (0 : ℝ) < 1 / 4) ht) hl)]
  linarith only [mul_nonneg hy (mul_pos ht hl).le]

/-- At a positive upper coordinate t with logarithm of t squared
at least 43, the sieve bounds the increment in psi from v squared
by four times the length plus the explicit endpoint loss times t.
This is the existing medium sieve at its natural logarithmic scale. -/
theorem psi_sieve_square {v t : ℝ} (hv : 0 < v) (ht : v ≤ t) (hl : 43 ≤ Real.log (t ^ 2)) :
    Chebyshev.psi (t ^ 2) - Chebyshev.psi (v ^ 2) ≤
      4 * (t ^ 2 - v ^ 2) + t * psiSieveLoss (Real.log (t ^ 2)) := by
  have ht0 := hv.trans_le ht
  have hs := pow_le_pow_left₀ hv.le ht 2
  have hp : 0 < Real.log (t ^ 2) := by linarith only [hl]
  have ht1 := (Real.log_pos_iff (sq_nonneg t)).mp hp
  have he := medium_psi_interval hl (sq_nonneg v) hs ht1.le
  obtain ⟨hf, hg⟩ := psi_sieve_exp ht0 rfl
  have hr (l : ℝ) (hl0 : 0 < l) : 231.04 * t / l ^ 2 * l = t * (231.04 / l) := by
    rw [sq, ← div_div, div_mul_cancel₀ _ hl0.ne', mul_comm 231.04 t, mul_div_assoc]
  rw [hf, hg, add_mul, add_mul, hr _ hp] at he
  rw [psiSieveLoss]
  linarith only [he, psi_sieve_main hp (sub_nonneg.mpr hs)]

/-- Multiplying the signed slope by its positive coordinate
gives the original unnormalized Chebyshev error. This removes
division before the increment estimates are used. -/
theorem psiSquareSlope_mul {v : ℝ} (hv : 0 < v) :
    v * psiSquareSlope v = Chebyshev.psi (v ^ 2) - v ^ 2 := by
  rw [psiSquareSlope, mul_sub, mul_div_cancel₀ _ hv.ne', sq]

/-- A relative upper bound for the error at the lower endpoint
implies that the signed slope falls at rate at most α. Multiply
by the upper endpoint and use monotonicity of psi. -/
theorem psi_sieve_fall {v t α : ℝ} (hv : 0 < v) (ht : v ≤ t) (ha : 2 ≤ α)
    (hp : psiSquareSlope v ≤ (α - 2) * v) : psiSquareSlope v ≤ psiSquareSlope t + α * (t - v) := by
  have he : psiSquareSlope v + t + v ≤ α * t := by
    linarith only [hp, mul_nonneg (show 0 ≤ α - 1 by linarith only [ha]) (sub_nonneg.mpr ht)]
  have hm := Chebyshev.psi_mono (pow_le_pow_left₀ hv.le ht 2)
  have ht0 := hv.trans_le ht
  apply (mul_le_mul_iff_of_pos_left ht0).mp
  linarith only [psiSquareSlope_mul hv, psiSquareSlope_mul ht0, hm,
    mul_le_mul_of_nonneg_right he (sub_nonneg.mpr ht)]

/-- A relative lower bound for the error at v and the sieve bound
for the increment through t imply that the signed slope increases
at rate at most γ with one additive loss at the upper logarithm. -/
theorem psi_sieve_rise {v t γ : ℝ} (hv : 0 < v) (ht : v ≤ t) (hg : 6 ≤ γ)
    (hl : 43 ≤ Real.log (t ^ 2)) (hp : (6 - γ) * v ≤ psiSquareSlope v) :
    psiSquareSlope t ≤ psiSquareSlope v + γ * (t - v) + psiSieveLoss (Real.log (t ^ 2)) := by
  have he : 3 * (t + v) - psiSquareSlope v ≤ γ * t := by
    linarith only [hp, mul_nonneg (show 0 ≤ γ - 3 by linarith only [hg]) (sub_nonneg.mpr ht)]
  have ht0 := hv.trans_le ht
  apply (mul_le_mul_iff_of_pos_left ht0).mp
  linarith only [psiSquareSlope_mul hv, psiSquareSlope_mul ht0, psi_sieve_square hv ht hl,
    mul_le_mul_of_nonneg_right he (sub_nonneg.mpr ht)]

/-- On a ray starting at a positive a with log of a squared at
least 43, relative bounds on the slope yield the two-sided input.
The additive loss can be fixed at the lower logarithm since the
sieve loss is decreasing. The displacement is that loss divided
by the sum of the two rates. -/
theorem psi_sieve_bounds {a α γ : ℝ} (ha : 0 < a) (hl : 43 ≤ Real.log (a ^ 2)) (ha' : 2 ≤ α)
    (hg : 6 ≤ γ) (hag : α ≤ γ)
    (hr : ∀ v ≥ a, (6 - γ) * v ≤ psiSquareSlope v ∧ psiSquareSlope v ≤ (α - 2) * v) :
    PsiSlopeBounds a α γ (psiSieveLoss (Real.log (a ^ 2)) / (α + γ)) := by
  have hp := two_pos.trans_le ha'
  have hs := add_pos hp (hp.trans_le hag)
  refine ⟨ha', hag, (div_pos (psiSieveLoss_pos hl) hs).le, ?_, ?_⟩
  · exact fun v hv _ ht => psi_sieve_fall (ha.trans_le hv) ht ha' (hr v hv).2
  intro v hv t ht
  have he := Real.log_le_log (pow_pos ha 2) (pow_le_pow_left₀ ha.le (hv.trans ht) 2)
  rw [mul_div_cancel₀ _ hs.ne']
  exact
    (psi_sieve_rise (ha.trans_le hv) ht hg (hl.trans he) (hr v hv).1).trans
      (add_le_add_right (psiSieveLoss_anti hl he) _)

/-- An unconditional pair of rates on the ray from a with log of
a squared at least 43. The linear upper bound gives α equal to 2.11,
while nonnegativity of psi gives γ equal to seven. The shift is the
sieve loss divided by the sum of these rates. -/
theorem psi_sieve_bounds_linear {a : ℝ} (ha : 0 < a) (hl : 43 ≤ Real.log (a ^ 2)) :
    PsiSlopeBounds a (211 / 100) 7 (psiSieveLoss (Real.log (a ^ 2)) / (211 / 100 + 7)) := by
  apply psi_sieve_bounds ha hl (by norm_num only) (by norm_num only) (by norm_num only)
  intro v hv
  have hv0 := ha.trans_le hv
  constructor
  · apply (mul_le_mul_iff_of_pos_left hv0).mp
    linarith only [psiSquareSlope_mul hv0, Chebyshev.psi_nonneg (v ^ 2)]
  apply (mul_le_mul_iff_of_pos_left hv0).mp
  linarith only [psiSquareSlope_mul hv0, Arithmetic.psi_le_111 (sq_nonneg v)]

/-- A positive v with logarithm of v squared at least 43 exceeds
one million. Use twenty powers of exp one and its lower bound by
two. This also ensures the cutoff in the five-term inequalities. -/
theorem psi_sieve_coordinate {v : ℝ} (hv : 0 < v) (hl : 43 ≤ Real.log (v ^ 2)) : 1000000 ≤ v := by
  have hh : 0 < (2 : ℝ) := two_pos
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have hp := pow_le_pow_left₀ hh.le he 20
  have ht : (20 : ℕ) * (1 : ℝ) ≤ Real.log (v ^ 2) / 2 := by
    norm_num only [Nat.cast_ofNat]
    linarith only [hl]
  rw [← Real.exp_natCast_mul] at hp
  have hr := hp.trans (Real.exp_le_exp.mpr ht)
  rw [(psi_sieve_exp hv rfl).1] at hr
  linarith only [hr]

/-- The unconditional five-term bounds at v squared and the linear
upper bound at v squared over six give relative errors at most
0.07872 down and 0.10631 up once v is at least one million.
Use the elementary logarithm bound at v for both remainders. -/
theorem psi_sieve_relative {v : ℝ} (hv : 1000000 ≤ v) :
    (6 - 6.07872) * v ≤ psiSquareSlope v ∧ psiSquareSlope v ≤ (2.10631 - 2) * v := by
  have hv0 : 0 < v := by linarith only [hv]
  have hs := mul_le_mul_of_nonneg_left hv hv0.le
  have ht : 30 ≤ v ^ 2 := by linarith only [hv, hs]
  have hl : Real.log (v ^ 2) ≤ 2 * (v - 1) := by
    rw [Real.log_pow, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hv0) two_pos.le
  have he := Arithmetic.chebyshevSlope_bounds
  constructor
  · apply (mul_le_mul_iff_of_pos_left hv0).mp
    linarith only [psiSquareSlope_mul hv0, hs, hl, Arithmetic.psi_lower_fiveTerm ht,
      mul_le_mul_of_nonneg_right he.1 (sq_nonneg v)]
  apply (mul_le_mul_iff_of_pos_left hv0).mp
  linarith only [psiSquareSlope_mul hv0, hs, hl, Arithmetic.psi_diff_upper_fiveTerm ht,
    mul_le_mul_of_nonneg_right he.2 (sq_nonneg v),
    Arithmetic.psi_le_111 (show 0 ≤ v ^ 2 / 6 by linarith only [ht])]

/-- With no zero hypothesis and log of a squared at least 43, one
may use the rates 2.10631 and 6.07872 throughout the ray from a.
Apply the five-term inequalities once at each lower endpoint. -/
theorem psi_sieve_bounds_five {a : ℝ} (ha : 0 < a) (hl : 43 ≤ Real.log (a ^ 2)) :
    PsiSlopeBounds a 2.10631 6.07872 (psiSieveLoss (Real.log (a ^ 2)) / (2.10631 + 6.07872)) := by
  apply psi_sieve_bounds ha hl (by norm_num only) (by norm_num only) (by norm_num only)
  exact fun _ hv => psi_sieve_relative ((psi_sieve_coordinate ha hl).trans hv)

/-- For L at least 43, exp of L over four is at least 36000.
Split off the integer part ten and use the exponential tangent on
the remaining three quarters. This avoids numerical square roots. -/
theorem psi_sieve_exp_lower {L : ℝ} (hl : 43 ≤ L) : 36000 ≤ Real.exp (L / 4) := by
  have ht : (2.7 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have he := pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 2.7) ht 10
  rw [← Real.exp_natCast_mul] at he
  have hu := Real.add_one_le_exp (3 / 4)
  have h := mul_le_mul he hu (by norm_num only) (Real.exp_pos _).le
  rw [← Real.exp_add, Nat.cast_ofNat] at h
  refine le_trans ?_ (h.trans (Real.exp_le_exp.mpr ?_))
  · norm_num only
  linarith only [hl]

/-- For L at least 43, the full sieve loss is at most 231.1 over L.
Compare the square of L to its exponential tangent at 43 and use
the lower bound for exp of 43 over four. -/
theorem psiSieveLoss_le {L : ℝ} (hl : 43 ≤ L) : psiSieveLoss L ≤ 231.1 / L := by
  have hp : 0 < L := by linarith only [hl]
  have hh : L ≤ 43 * Real.exp ((L - 43) / 8) := by
    linarith only [hl, Real.add_one_le_exp ((L - 43) / 8)]
  have hs := pow_le_pow_left₀ hp.le hh 2
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add] at hs
  have he :=
    mul_le_mul_of_nonneg_right (psi_sieve_exp_lower (le_refl 43))
      (Real.exp_pos ((L - 43) / 8 + (L - 43) / 8)).le
  rw [← Real.exp_add, show 43 / 4 + ((L - 43) / 8 + (L - 43) / 8) = L / 4 by ring] at he
  rw [psiSieveLoss, ← le_sub_iff_add_le', ← sub_div, Real.exp_neg, ← div_eq_mul_inv,
    div_le_div_iff₀ (Real.exp_pos _) hp]
  linarith only [hs, he, sq_nonneg L]

/-- Given the two sieve rates and three verified rounding inequalities
for the additive loss, the area coefficient and the box variance,
the pointwise upper bound can be stated using only those rounded
constants and a logarithm. The excess and h squared are nonnegative. -/
theorem psi_error_sieve_round {u h B α γ A C D : ℝ} (hu : 0 < u) (hl : 43 ≤ Real.log ((u / 4) ^ 2))
    (hh : 0 < h) (hw : h ≤ u / 4) (hb : 0 ≤ B)
    (hs : PsiSlopeBounds (u / 4) α γ (psiSieveLoss (Real.log ((u / 4) ^ 2)) / (α + γ)))
    (ha : α / (α + γ) * 231.1 ≤ A) (hc : 2 * α * γ / (α + γ) ≤ C) (hd : α * γ / 12 ≤ D) :
    |Chebyshev.psi (u ^ 2) - u ^ 2| / Real.sqrt (u ^ 2) ≤
      B + A / Real.log ((u / 4) ^ 2) +
        Real.sqrt (C * psiSquareExcess (u / 4) (3 * u / 2) h B + D * h ^ 2) := by
  have hp := two_pos.trans_le hs.fallSlope
  have hm := (div_pos hp (add_pos hp (hp.trans_le hs.riseSlope))).le
  have hr := mul_le_mul_of_nonneg_left (psiSieveLoss_le hl) hm
  rw [← mul_div_assoc (α / (α + γ))] at hr
  refine
    (psi_error_two_sides hs hu le_rfl hh hw hb).trans
      (add_le_add (add_le_add_right ?_ _)
        (Real.sqrt_le_sqrt
          (add_le_add (mul_le_mul_of_nonneg_right hc (psiSquareExcess_nonneg _ _ _ _)) ?_)))
  · rw [← mul_div_assoc, ← div_mul_eq_mul_div]
    exact hr.trans (div_le_div_of_nonneg_right ha (by linarith only [hl]))
  rw [← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right hd (sq_nonneg h)

/-- For log of the squared lower endpoint at least 43, the unconditional
all-point bound uses 59.5 divided by that logarithm plus the square
root of 3.129 times the excess and 1.067 times h squared, in addition
to B. Round the rates furnished by the five-term arithmetic proof. -/
theorem psi_error_sieve {u h B : ℝ} (hu : 0 < u) (hl : 43 ≤ Real.log ((u / 4) ^ 2)) (hh : 0 < h)
    (hw : h ≤ u / 4) (hb : 0 ≤ B) :
    |Chebyshev.psi (u ^ 2) - u ^ 2| / Real.sqrt (u ^ 2) ≤
      B + 59.5 / Real.log ((u / 4) ^ 2) +
        Real.sqrt (3.129 * psiSquareExcess (u / 4) (3 * u / 2) h B + 1.067 * h ^ 2) := by
  exact
    psi_error_sieve_round hu hl hh hw hb (psi_sieve_bounds_five (by linarith only [hu]) hl)
      (by norm_num only) (by norm_num only) (by norm_num only)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
