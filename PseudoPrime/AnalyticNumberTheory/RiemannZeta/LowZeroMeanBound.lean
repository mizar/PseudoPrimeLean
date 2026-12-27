/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZeroShiftMass
public import PseudoPrime.Analysis.CenteredMeanIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A common local residue gives a lower bound for centered means -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The local integral at the isolated ordinate y has a common main
term B for every shift of absolute value at most 1/2. Its scaled norm
is at least 3.8 and the scaled error is at most 115/L. This predicate
specifies the local contour estimate needed to apply the mean bound
to the oscillatory complex integrand f at a given log scale L. -/
def HasLowShiftResidue (f : ℝ → ℂ) (L y : ℝ) : Prop :=
  ∃ B : ℂ,
    19 / 5 ≤ y * ‖B‖ ∧
      ∀ s ∈ Set.Icc (-(1 / 2)) (1 / 2),
        ‖(∫ t in y - 23 / 40 + s..y + 23 / 40 + s, f t) - B‖ ≤ 115 / L / y

/-- Assume that the scaled main term has norm at least 3.8 and that the
scaled error is at most 115/L. The reverse triangle inequality then
bounds the scaled norm of the full integral J from below. -/
private theorem scaled_norm_lower {y L : ℝ} {J B : ℂ} (hy : 0 < y) (hb : 19 / 5 ≤ y * ‖B‖)
    (he : ‖J - B‖ ≤ 115 / L / y) : 19 / 5 - 115 / L ≤ y * ‖J‖ := by
  rw [norm_sub_rev] at he
  have h := (le_div_iff₀ hy).mp ((norm_sub_norm_le B J).trans he)
  linarith only [hb, h]

/-- If the translated integrals at y have a common main term and
0 < r ≤ 1/2, the integral of the centered mean over the unshifted
interval keeps the same lower bound. Average before taking the norm. -/
theorem HasLowShiftResidue.mean_lower {f : ℝ → ℂ} {L y r : ℝ} (h : HasLowShiftResidue f L y)
    (hy : IsolatedLowZero y) (hf : ∀ a b, IntervalIntegrable f MeasureTheory.volume a b)
    (hr : 0 < r) (hr' : r ≤ 1 / 2) :
    19 / 5 - 115 / L ≤ y * ‖∫ t in lowShiftInterval y, Analysis.centeredMean r f t‖ := by
  obtain ⟨B, hb, he⟩ := h
  have ho : y - 23 / 40 ≤ y + 23 / 40 := by linarith only
  unfold lowShiftInterval
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ho]
  apply scaled_norm_lower (by linarith only [hy.lower]) hb
  exact
    Analysis.integral_centeredMean_close hr hf fun s hs =>
      he s (Set.Icc_subset_Icc (neg_le_neg hr') hr' hs)

/-- For L ≥ 50 the predicted residual amplitude 3.8 − 115/L is
at least 1.5. This makes squaring and scaling legitimate. -/
private theorem low_residual_pos {L : ℝ} (hL : 50 ≤ L) : 3 / 2 ≤ 19 / 5 - 115 / L := by
  have h : 115 / L ≤ 23 / 10 := by
    rw [div_le_iff₀ (by linarith only [hL] : 0 < L)]
    linarith only [hL]
  linarith only [h]

/-- Under RH, assume local interval integrability and the common
residue bound at each isolated zero. For L ≥ 50, c ≥ 0 and radius
0 < r ≤ 1/2, the weighted mean square on every [a,b] containing
[12,100] with c+a ≥ 0 is at least 0.49 (3.8 − 115/L)².
Sum on the 29 disjoint intervals, then use nonnegativity outside.
The only local analytic input on f is the stated residue estimate. -/
theorem low_mean_mass (hRH : RiemannHypothesis) {f : ℝ → ℂ} {L r c a b : ℝ} (hL : 50 ≤ L)
    (hr : 0 < r) (hr' : r ≤ 1 / 2) (hc : 0 ≤ c) (ha : a ≤ 12) (hb : 100 ≤ b) (hp : 0 ≤ c + a)
    (hf : ∀ p q, IntervalIntegrable f MeasureTheory.volume p q)
    (h : ∀ y, IsolatedLowZero y → HasLowShiftResidue f L y) :
    49 / 100 * (19 / 5 - 115 / L) ^ 2 ≤
      ∫ t in Set.Icc a b, (c + t) * ‖Analysis.centeredMean r f t‖ ^ 2 := by
  have hv := Analysis.continuous_centeredMean hf r
  have hm : 0 ≤ 19 / 5 - 115 / L := by linarith only [low_residual_pos hL]
  apply
    le_trans (low_shift_mass hRH hm hc hv.continuousOn fun y hy => (h y hy).mean_lower hy hf hr hr')
  apply
    MeasureTheory.setIntegral_mono_set
      ((continuousOn_const.add continuousOn_id).mul (hv.continuousOn.norm.pow 2)).integrableOn_Icc
  · exact
      MeasureTheory.ae_restrict_of_forall_mem measurableSet_Icc fun t ht =>
        mul_nonneg (hp.trans (add_le_add_right ht.1 c)) (sq_nonneg _)
  · exact Filter.Eventually.of_forall fun _ ht => Set.Icc_subset_Icc ha hb ht

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
